# Matching the same low-product side of the signed local discrepancy

Retain all parameters, smooth prime boxes and kernel of LowProductAnnulus.
In its (1), one can subtract the local prediction
 sum_{d,e>=2,(d,e)=1} K/(de) sum_r S_de(r)
       (F_d*F'_e)(r/K) W((r-K)/H),
 F_d(u)=b(u) omega(Ku/(dP)) w(Ku/(dA)),
 F'_e(u)=b(u) omega(Ku/(eP)) w'(Ku/(eB)).
Here the convolution is continuous and S_de is the local series of
SmoothLocalFifth. The resulting signed discrepancy still has a power
saving. This maintains identical physical masks on both sides.

Indeed it suffices to treat the local term separately. Use AllPowerLocal
with D1=K/A, D2=K/B and profiles
 omega1(x)=omega(A x/P)w(x), omega2(x)=omega(B x/P)w'(x).
Although these profiles vanish near infinity instead of tending to one,
the Mellin inversions on positive real parts and all subsequent estimates
apply unchanged: the supports are fixed compact subsets of (0,infty)
and the scaled derivatives are uniformly bounded, since the omega
transition on that support requires A/P or B/P bounded. In particular
the Mellin transforms decrease rapidly uniformly, and the proof of the
low-frequency case in JointSmoothLocalHalf works with the same change.
Both D_i lie in [1,K] for active boxes.

Use §3 of LowProductAnnulus to split the frequency weight exactly.
In absolute value the total local mass before applying a frequency
mask is at most K^(2+o(1)), by the elementary coprime bound
S_de(r) <<_eps (der)^eps for r>=1, the support r<=2K and harmonic
sums over d,e. Thus the small and very large frequencies are negligible
up to the same power savings as in that section. Every remaining smooth
frequency shell U satisfies K^theta << U << M K^a <= K^(1-delta+a).
Apply AllPowerLocal with a fixed smaller power-separation parameter
and sum over the logarithmically many shells. A smooth partition on
fixed doubled intervals may be used, since their normalized frequency
profiles have uniformly bounded derivatives. The result treats
complete selected boxes, not a sharp cut through individual prime
pairs in boundary boxes.
