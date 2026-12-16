# Many aligned signed shells and a maximal exponential bound for actual peaks

Paper theorem under ordinary RH. Use AdaptiveSpectralPeak, AdditiveSaddle §1,
MicrolocalRH (3) and TruePersistence, including their boundary conventions.
Put λ=1+log X, W=Xλ², E=E_X, and retain the real sharp L_R of
AdaptiveSpectralPeak (not its modulus). Let A(n) be the true centered
ordered triangle. All constants below are uniform. No randomness in the
primes or in zero phases is assumed.

## 1. All cutoffs at once via a binary tree

Let M=2^K be the smallest power of two ≥4X, and let Ω={0,…,M−1}.
For n∈Ω put
  F(n)=[E(0)²/2 + PV ∫_{|t|≤1/2} e(−nt)E(t)²/(1−e(t)) dt]/W.
For n≤3X this is exactly A(n)/W. Beyond 3X this is just a convenient
extension. For 0≤k≤K let M_k(n) be the mean of F on the dyadic cell
of length d_k=M/2^k containing n. Then M_0=O(1/λ²).
Define the TRUE signed shell
  S_l(n)=W^{-1}∫_{2^{l−1}/M<|t|≤2^l/M} e(−nt) E(t)²/(1−e(t)) dt,
  1≤l≤K−1,
and a_l by replacing the integrand by its absolute value. By the local
energy estimate and global Parseval (for the final O(1) shells),
  |S_l(n)|≤a_l≪(1+l)²/λ².                                               (1)
The remaining atom and |t|≤1/M integral are O(1/λ²) uniformly on Ω:
as in AdditiveSaddle §1, E=O(√X), E'=O(X^{3/2}) near zero and n=O(X).

For k≤K−1, n∈Ω and any real y with |y−n|≤C₀d_k and |y|≤10M,
  |M_k(n)−L_{d_k}(y)/W| ≪_{C₀} (1+k)²/λ².                               (2)
For l≤k replacing the cell average of e(−mt) by e(−yt) costs
O_{C₀}(2^{l−k}); for l>k the geometric average costs O(2^{k−l}).
Sum against (1); the atom and small integral are harmless. The same
comparison holds for any R with d_k≤R≤2d_k, since the difference of
the two cutoffs meets at most one extra shell. For k=K, M_K=F and
the full-circle formula itself applies at y=n. In particular the true
increments obey |M_k−M_{k−1}|≪(1+k)²/λ². More precisely their envelope is
  C[2^{−k}/λ² + ∑_l 2^{−|k−l|}a_l].                                      (3)
Indeed the atom cancels in the difference, the lowest integral gains
2^{−k} by subtracting phases (bound E² by O(X) there), and the same
geometric estimates apply to both child and parent.

Equip Ω with counting probability. At any parent interval I the increment
at the next level equals ε_k c_I, where ε_k is +1 on its left half,
−1 on its right half, and c_I is half the left-minus-right mean of F.
Thus ε_k is a fair bit given the prefix; c_I is fixed given that prefix,
with its actual sign and dependence on the primes. This is a deterministic
identity over integer centers, not an independence hypothesis on arithmetic
quantities. Write V_k(n)=∑_{i≤k} c_{I_{i−1}(n)}².
For any starting cell I at depth h and any h<k≤K,
  Pr_I(∃i∈(h,k]: |M_i−M_h|≥u and V_i−V_h≤v) ≤ 2 exp(−u²/(2v))            (4)
for u,v>0. Indeed exp(θ(M_i−M_h)−θ²(V_i−V_h)/2) is a nonnegative
supermartingale since cosh z≤exp(z²/2). Stop at the first crossing for
one sign, use θ=u/v and repeat for the opposite sign. This proves (4)
also for the maximum over adaptive stopping rules. Deterministically
  V_k−V_h ≪ λ^{−4}∑_{h<i≤k}(1+i)^4;
also V_K≪λ^{−4}+∑_l a_l² by (3) and Cauchy with geometric weights.

Consequently, for B above an absolute constant, 2≤R₀≤M/2,
  #{n∈Ω : sup_{R₀≤R≤M} |L_R(n)|≥BW}
      ≪ X exp(−c B² λ⁴/(1+log(M/R₀))⁵).                                  (5)
Use (2) at d_k≤R<2d_k, k≤⌈log₂(M/R₀)⌉, and (4) at h=0.
If a cutoff is larger than M its entire low part is O(X) for n∈Ω.
The same bound with R₀=2 holds for |A(n)|≥BW on n∈[X,2X] by (4)
through depth K. This last result is O(X exp(−c B²/λ)), nontrivial in
particular for B/√λ large. The localized estimate (4) is stronger than
a single global count, since it controls new excursions inside every
dyadic parent. The conclusion is not a bound on the maximum over n.

## 2. A necessary event for one genuine peak

Assume n∈[X,2X] and |A(n)|≥BW; let s=sgn A(n), B sufficiently large.
Take r=min(⌊X/16⌋,⌊⌈λ²⌉exp(c₁ B)⌋) from TruePersistence. Every integer
in [n−r,n+r] has sF≥B/2. For each depth k with d_k≤r and each y with
|y−n|≤r/2, d_k≤r/2, the entire cell containing ⌊y⌋ lies on that plateau
(up to harmless endpoint rounding, or take d_k≤r/4). In particular
s M_k(n)≥B/2 for every d_k≤r; (2) gives s L_R(n)/W≥B/2−O(1)
simultaneously for 2≤R≤r. This also follows from the moving-average
comparison on integer R, but (2) controls the single nested tree.

Let h=⌊λ^{2/3}⌋. By (1) the first h shells total O(1), including the
atom. Let k*=⌈log₂(M/r)⌉. Necessarily k*>h (for B large) and for all
k*≤k≤K−1,
  s ∑_{h<l≤k} S_l(n) ≥ B/3.                                              (6)
Indeed the partial sum including its low part is exactly L_{d_k}(n)/W.
At the earliest cutoff k*, put m=k*−h. There are at least
  c B λ²/(1+k*)² distinct l∈(h,k*] with s S_l(n) ≥ B/(6m).               (7)
All other shells can contribute at most B/6 in total, while each selected
one contributes at most C(1+k*)²/λ². This is at least c' B separate
aligned shells, not one unusually large shell. The threshold per shell
is B/(6m), not a fixed proportion of its individual bound.
Moreover if x lies within c₂ (B/m)d_{k*} of n, with c₂ sufficiently small,
then those same selected shells retain s S_l(x)≥B/(12m). This follows by
differentiating, |S'_l|≤2π a_l/d_l≪1/d_{k*}. Formula (7) concerns actual
signed integrals; it does not require distinct exceptional chirp samples.

There is an equivalent prefix constraint with a particularly explicit
arithmetic meaning. Put I_0=[a,a+2d)∩ℤ for a parent at depth i−1 whose
children have integer length d. If I_0⊆[0,3X], then
  c_{I_0}=−(2dW)^{-1}∑_{m=a}^{a+d−1}∑_{m<r'≤m+d}
                    ∑_{u+v=r', u,v≥1}(Λ(u)−1)(Λ(v)−1).                   (8)
It is exactly a triangularly weighted sum of true centered Goldbach
coefficients. At the peak ∑_{h<i≤k*} s ε_i c_{I_{i−1}} ≥ B/3 because
M_h=O(1). All these parent cells lie within [0,3X] for large X, so (8)
applies. Hence the same count as (7), with changed absolute constants,
is forced on correctly signed bit predictions in this true arithmetic
test. This argument does NOT identify one Haar increment with one
frequency shell; the two counts are separate consequences of the peak.

The remaining issue is a deterministic prohibition of such an exceptional
prefix. For B=o(λ), even exp(−c B²/λ) can leave exponentially many
dyadic cells relative to scale r; the martingale estimate cannot itself
exclude this event. No unproved random-phase assumption is made.
