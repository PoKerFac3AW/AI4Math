# Arithmetic dual XXI — an absolute masked bound through the smooth-factor transition

Use SmoothFactors, its exact Z, X=Tpc, and either actual gate C. Let B≥1 grow at most as a fixed power of log T. One may discard **all**
   d ≤ Tc B
in SmoothFactors (3), at cost O_ε(B/L)+O_{A,ε}(T^−A) in A, with L=log T. In particular take B=o(L). This holds even with arbitrary extra masks of modulus ≤1 depending on p,c,d but not on m=N/d. The proof is independent of RH and uses no distribution estimate for primes in progressions. It is a bound on the smooth-factor expansion, not a claim that the original high d prime was short.

## 1. Local harmonic mass of the actual finite differences

For fixed J≥3 put
   b(d)=∫ |F̂(ξ)| (1+|ξ|)^J |β_ξ(d)| dξ.
Then for 2≤D≤T³,
   Σ_{D<d≤2D} b(d)/d ≪_{J,ε} 1/L.                               (1)
Indeed β_ξ(r^k)=exp(i(k−1)ξu_r)(exp(iξu_r)−1), so
   |β_ξ(r^k)|≤min(2,|ξ|u_r).
The Euler majorant ∑_{d≤2T³}|β_ξ(d)|/d is ≪(2+|ξ|)^C for an absolute C: split at u_r=1/(2+|ξ|), using the Mertens log-weighted sum below and the unweighted sum above. If the splitting point is below 2 use log T≪2+|ξ| directly. The terms with some exponent ≥2 have total mass ≪poly(2+|ξ|)/L by marking that prime and summing ∑_r log r/(r(r−1)). For the remaining d>1 mark any prime r|d and sum over d=rj. At fixed j,
   Σ_{D/j<r≤2D/j} |β_ξ(r)|/r ≪ |ξ|/L
by the dyadic Chebyshev bound, also for intervals starting below 2. This proves (1) after Fourier integration. The same b(d) bounds the first J derivatives in z of
   w(z) W_C(d,dm),   m=(X/d)z,
by (1)–(2) of SmoothFactors, with constants depending on w,J. The formula for W_C is used on positive real m by continuation of the test only, with no continuation of arithmetic weights.

## 2. Sum the prime divisors of a true nonzero integer

Fix c,d and write M=X/d, H=p/M=d/(Tc), which is independent of p. If p|d the m-sum vanishes. Otherwise its discrete Fourier expansion on the units, extended by zero on multiples of p, has coefficient at h mod p
   1_{p|d−hc} − 1/(p−1)    if p∤h,       0 if p|h.
Consequently by Poisson the normalized m-sum after division by X costs at most
   ≪ b(d)/d · Σ_{h≠0,p∤h} (1+|h|/H)^−J [1_{p|d−hc}+1/(p−1)].
This retains the zero-mode cancellation; a zero-mode estimate for the positive majorant alone would fail. The normalizing Mellin convention for w only changes a harmless Fourier constant.

For h with d≠hc, summing the bracket over T^.69<p≤T gives
   ≪ 1+log(2+|h|)/L
because a nonzero integer d−hc has at most log(2+|d−hc|)/(.69 L) such prime factors, and the reciprocal prime mass on that interval is bounded. For d=hc one has h/H=T, so even a crude T primes gives O(T^(1−J)). Thus after summing p the preceding bound is
   ≪ b(d)/d · [ H^J 1_{H≤1} + H 1_{1<H≤B} + T^(1−J) ],
for d≤TcB, since log(2+B)≪L. The argument is valid after multiplying each p,c,d block by any bounded mask. Terms d≤K are already controlled to all powers by SmoothFactors; hence d=1 need not enter (1).

Dyadic summation of (1) with those geometric weights costs O_ε(B/L) plus an arbitrarily small power error by choosing J large. Finally
   Σ_{c≤T^.30} μ²(c) C₀(c)/(L φ(c)) ≪ 1
by the Euler residue or positive harmonic bound of PrimeLift, and f′,u_p G_ε are bounded. This proves the estimate. For d≫Tc the growing number H of real shifts, not a missing diagonal, is precisely the loss in this argument. No estimate for all larger d is inferred.

