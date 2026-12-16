# Two-path carry compatibility and exact diagonal energy

All sums over triangle pairs use positive integers a,b with a+b ≤ N. Let C_d(a,b)=floor((a+b)/d)-floor(a/d)-floor(b/d), and let D_d(a,b)=C_d(a,b)-C_d(a-1,b)=1_{d|a+b}-1_{d|a}. The other path has derivative D_e(b,a).

## Exact cross-modulus identity

If lcm(d,e)>N, write A=floor(N/d), B=floor(N/e), and T=number of (u,v) in [A] × [B] with du+ev≤N. Then
[
sum_{a+ble N}D_d(a,b)D_e(b,a)=T-AB.
]
The common-total contact is zero. The two endpoint-total cross terms count respectively the disjoint cases du<ev and ev<du, and cover the box because a common endpoint cannot occur below the lcm. The remaining endpoint-endpoint term is T. If δ_d=d(A+1)-N and δ_e=e(B+1)-N, reflecting the box gives
[
2T=AB-#{(u,v)in[A]	imes[B]: N<du+ev<N+delta_d+delta_e}.
]
So there is a two-path sign, but its centered remainder is a real central strip, not automatically small.

## Prime endpoints and the limit of this structural check

For a prime p≤N, let G_p(a,b)=sum_{k≤N/p} μ(k) D_{kp}(a,b). Divisor inversion gives
[
G_p(a,b)=1_{a+b=p}-1_{a=p}.
]
For distinct primes p,q>sqrt(N) all the moduli kp,lq meet the cross-modulus hypothesis above. The same identity after Mobius filtering becomes
[
sum_{a+ble N}G_p(a,b)G_q(b,a)=1_{p+qle N}-1
]
because the box term factors and sum_k μ(k) floor(N/(kp))=1. On the diagonal it gives instead
[
sum_{a+ble N}G_p(a,b)G_p(b,a)=c_p,qquad c_p=p-1+1_{2ple N}.
]
The cross-modulus identities and signs do not involve the prime weights. Therefore they are shared *exactly* by the genuine-prime-supported moment-null trades in TriangleBoundary_MomentNullTrade.md. Together with the coarse conditions there, they still do not imply the target triangle bound. This is not a counterexample to a theorem using additional hypotheses on the exact numerical energies.

## Positive diagonal rigidity, conditional on the exact energy

A different invariant is the numerical weighted diagonal energy, sum_p c_p w(p)^2: at the true weights w(p)=log p it also equals sum_p c_p log(p) w(p). Suppose a change r=w-log is supported on true primes p in a fixed proportional band [cN,dN], 0<c<d≤1. Suppose it preserves all polynomial moments through degree D≥1, and preserves the weighted diagonal energy exactly. Expanding that energy and subtracting the true one yields
[
E_r:=sum_p c_p r(p)^2=-2sum_p c_plog(p),r(p).
]
Choose a degree-D polynomial approximating x log x uniformly on [c,d] with error O(exp(-kappa D)); for example, expand log x about (c+d)/2 and truncate its geometric-ratio Taylor series after degree D-1. The linear term p log N is also killed by the moments. The difference between c_p and p is at most one. Consequently
[
 E_rll (N e^{-kappa D}+log N)|r|_1.
]
Cauchy–Schwarz with weights c_p asymptotic to N, and the bound O(N/log N) for the number of primes in the band, gives
[
 |r|_1^2ll E_r/log N,qquad
 |r|_1ll N e^{-kappa D}/log N+1.
]
More generally if the diagonal energy is only known to tolerance Delta in absolute value, the last bound acquires the extra term O(sqrt(Delta/log N)) by the quadratic inequality. For D sufficiently large proportional to log N and exact diagonal data, the entire change in the centered triangle is O(sqrt(N) log^2 N) under RH, by expansion and the RH prefix estimate; the pure quadratic change is O(1).

This separates what the carry quotient loses from what an exact true-arithmetic diagonal datum restores. It does not estimate the true cross-modulus total; in particular it supplies no standalone proof of the required Goldbach bound.
