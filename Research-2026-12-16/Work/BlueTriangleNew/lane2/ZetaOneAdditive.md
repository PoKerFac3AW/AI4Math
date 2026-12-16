# From the size of ζ on Re s=1 to the full additive triangle

Paper theorem under ordinary RH. This uses only magnitude data on the
1-line, not an assumed bound for phases at the critical line. It proves
a deterministic no-alignment statement for primes above √N, gives a
lossless transfer at the level of weighted mean squares, and identifies
the missing strength. It does not prove the final log saving.

Use angular Fourier transforms Ĝ(h)=∫G(v)exp(−ihv)dv and e(x)=exp(2πix).
Take K large and real smooth w supported in a fixed compact subinterval
of (1/2,2), with uniformly bounded derivatives. Write
  P_K(u)=∑_p w(p/K) log p ·p^{−1−iu} −∫₀^∞ w(x/K)x^{−1−iu}dx.
The coefficients only use p>√K. Below, in the actual triangle, we
use K≥4√N so even p>√N throughout.

## 1. The exact 1-line projection and its uniform accuracy

Put G(v)=v w(exp(v)/K). Then exactly
  (1/π)∫_ℝ Ĝ(h) log|ζ(1+i(u−h))| dh
     =∑_{n≥1} Λ(n)w(n/K)n^{−1−iu}.                                       (1)
Indeed at real part 1+δ with δ>0 expand the absolutely convergent
logarithm into cosines at frequencies ±log n. G is supported on the
positive side, so Fourier inversion selects n^{-iu} and the factor
v cancels the log n denominator. Then let δ↓0. For clarity, under RH
log|ζ(1+δ+it)| is bounded in absolute value by C log(2+|t|) for |t|≥2,
0≤δ≤1. One proof subtracts the logarithmic derivatives of the complete
xi function at 1+δ+it and 2+it using the Hadamard product. The zero
terms are bounded by C∑_γ(1+|t−γ|²)^{-1}≪log(2+|t|) by RH and unit
counts. Stirling and absolute convergence on Re s=2 give the same
bound for ζ'/ζ on that horizontal segment. Integrate in the real
part. Near t=0 the pole costs O(1+|log|t||), locally integrable;
the remaining compact part is harmless. Schwartz decay now justifies
the limit. Higher powers on the right cost O(K^{-1/2}) uniformly,
by ∑_{p^a≤2K,a≥2} log p≪√K from Chebyshev. Thus subtracting those
explicit higher powers and the displayed continuous term recovers P_K.

At every real u one has
  |P_K(u)| ≪ K^{-1/2} log(2+|u|).                                        (2)
To check this apply the positive-support explicit formula (2) of
Zeta23FiniteArc to f(x)=w(x/K)x^{−1−iu}. Its pole is exactly the
subtracted integral. The nontrivial zero 1/2+iγ contributes
  −K^{−1/2+i(γ−u)} ∫w(y)y^{−3/2+i(γ−u)}dy.
The integral is O_A((1+|γ−u|)^{−A}) uniformly by smoothness. Sum the
unit counts with A=3. The trivial-zero correction is O(K^{-3}), and
the higher powers were paid above. This is a pointwise estimate, not
a statement for almost all u. It uses RH via the explicit formula;
a crude upper bound for |ζ(1+it)| by itself is not its proof.

In particular for every fixed A>0, simultaneously for 1≤|u|≤N^A and
every real θ,
  ∑_{√N<p≤N} (1−cos(u log p−θ))/p = log 2 + O_A(1/log N).                 (3)
Indeed partition the harmonic sum smoothly into dyadic pieces using a
fixed partition of unity. The two end regions have mass O(1/log N)
by Chebyshev since only boundedly many dyadic pieces straddle an endpoint.
On a full block replace w(y) in (2) by w(y)log K/log(Ky), still a
bounded smooth family, and divide by log K. Summing the errors gives
O_A(N^{-1/4}) by geometric decay; the main integrals together equal
∫_{√N}^N x^{-1−iu}dx/log x up to O(1/log N) in the two end regions.
This last integral is O(1/(|u| log N)) by integration by parts.
At u=0 the same calculation for the total mass gives log 2+O(1/log N).
Taking the real part after rotation proves (3). At u=0,θ=0 the
distance is zero; unrestricted uniform separation for all heights is
therefore false. The individual bound (2) has no such exclusion.

## 2. Exact coupling to additive frequencies, without a √V loss

Set
  D_K(t)=∑_p w(p/K) log p e(tp) −∫ w(x/K)e(tx)dx.
Let χ be smooth supported in (1/4,4), equal to one on supp w. By Mellin
inversion for this finite measure,
  D_K(t)=K/(2π) ∫ K^{iu} P_K(u) G_{Kt}(u) du,
  G_z(u)=∫ χ(y) exp(i[2πzy+u log y]) dy.                                  (4)
The factor K is forced: integrate against the measure w(x/K)/x
times prime log weights minus dx, and recover x via Mellin inversion
of yχ(y)e(zy) at y=x/K; K^{iu}x^{−iu}=(x/K)^{−iu}. For 1≤V and V≤K|t|≤2V the derivative in log y
vanishes only when u=−2πKty. Keep
  I_{V,t}={u: sign u=−sign t, V≤|u|≤60V}.
Off this interval G_{Kt}(u)≪_a (V+|u|)^{−a} by integration by parts.
By (2) the discarded part of D_K(t) is O(√K V^{−2}) using a=5.

On each sign of t the interval is fixed. Plancherel in t, followed
by Plancherel in log y, bounds the integral over the ENTIRE real t
axis of the squared retained term by
  C K ∫_{I_{V,t}} |P_K(u)|² du.
Indeed the inner Fourier amplitude is χ(y)∫_I K^{iu}P_K(u)y^{iu}du and
dy≍dy/y on the support. Restrict back to the shell and insert 1/|t|≤K/V.
Summing disjoint dyadic shells (the u intervals overlap only O(1)
times) gives, for 1/N≤1/K≤1/2,
  ∫_{1/N≤|t|≤1/2} |D_K(t)|² dt/|t|
   ≪ K[1+log(N/K)] + K² ∫_{1≤|u|≤60K} |P_K(u)|² du/|u|.                  (5)
At |t|≤1/K use (4), (2) and uniform rapid decay in u to get O(√K).
If K>N, the same inequality holds with log⁺(N/K), just omitting this
last subinterval and allowing a partial first shell. No stationarity is
asserted for all u in I; the interval safely contains every saddle.

## 3. Whole triangle and the missing estimate

Use the common extension E(t)=∑(Λ(m)−1)η(m/N)e(mt) of AdditiveSaddle.
Apply a fixed smooth dyadic partition ψ(m/K) to this extension and put
w(y)=ψ(y)η(Ky/N). Retain all dyadic K≥4√N with nonempty support, so
K≤4N. Omitted small terms have total mass O(√N) by Chebyshev.
All higher powers together cost O(√N) as well. The smooth continuous
main terms replace the corresponding unweighted sums with O(1) per
block uniformly on |t|≤1/2 by Poisson summation with two integrations
by parts. These errors cost O(N log N) in the weighted squared norm
on 1/N≤|t|≤1/2. The central PV and half-atom already cost O(N) under
RH as in AdditiveSaddle §1.

It follows from (5) and the triangle inequality for the weighted L²
norm that one sufficient input for the entire signed triangle is
  ∫_{1≤|u|≤60K} |P_K(u)|² du/|u| ≪ (log K)²/K                            (6)
for those smooth profiles, uniformly in K. Indeed ∑√K log K≪√N log N,
and ∑√(K(1+log⁺(N/K)))≪√N. The PV formula then bounds the whole
triangle by O(N log² N). A stronger sufficient pointwise bound
in (2) has √log(2+|u|) instead of log(2+|u|) through 60K.

But (2) gives only O((log K)³/K) in (6). Formula (3) is a genuine
deterministic exclusion of almost parallel harmonic prime phases,
yet it does not provide the centered precision in (6). The surviving
band u≈−2πKt y is exactly where the additive and multiplicative
phases meet; no off-resonance discard covers it. The projection (1)
uses the actual magnitude function at all nearby heights, not just
a bound for its maximum. This proof neither assumes nor establishes
the additional estimate (6), which is sufficient, not necessary.
