# Cross microboxes: exact conditional signed law of all common-factor rectangles

Use AH_SpectralMicrobox (4DC327D8), with a common w and D₀, and take
(x₁,x₂)=(.65,.70), η₁=.005, η₂=η₁/8, 0<δ<η₂/4. Choose any of its
smooth plateau tests for both arms. Put

 I_i(a)=∫ G_i(u) f_i(1−u+a) du,        W(s)=|D_δ(s)|².

Under ordinary RH and strong AH, for the TRUE complex mixed mean
E_w Y₁ conjugate(Y₂), let Q₁₂[g,h] restrict its entries to
g=(D₁,D₂), h=(N₁,N₂) exactly. Then for every fixed A,B≥0,

 Σ_{u_g≤A,u_h≤B} Q₁₂[g,h]
  = 1 − I₂(A) W(A) − W(−B) + I₂(A) W(A−B) + o(1).                 (1)

Integrate equivalently against any smooth mask on (a,b) with signed
density

    ∂_a∂_b [I₂(a) W(a−b)] = −I₂'(a) W'(a−b) − I₂(a) W''(a−b).

This holds at fixed δ as T→∞, not just in a subsequent small-δ limit.
There is no diagonal of matching original fractions. For instance if
δ<A=B<η₂, the lower rectangle has mass 2 even though the full mixed
mean has mass 1. Neighboring rectangles can have negative mass. This
is a necessary law, not an independent contradiction.

## 1. True near differences and the moving-centre identity

N₁,N₂ lie in disjoint log bands since 13η₂/4<3η₁/4. Both p bands are
disjoint and larger than the two denominators. The original ratios are
reduced. The only relevant differences satisfy

   0< |p₁D₁N₂−p₂D₂N₁| ≪ T^(δ+.001) N₁N₂ < T^.020

by smooth height integration. Hence p₁|D₂ or p₂|D₁ is impossible there,
and gh is exactly the gcd of the two products; far terms are negligible
in total variation. In particular g,h can be calculated without removing
any genuine near difference.

Define B₁₂(a,b) as the mixed mean after replacing each f_i'(u_D) by
f_i'(u_D+a) and each D_δ(u_p+u_D−u_N−1) by
D_δ(u_p+u_D−u_N−1+a−b), dropping D>N. Keep reduced labels and bound
D≤T^(x_i+2η_i), N≤T^(4η_i). The latter is automatic from the masks;
the rising derivative cannot occur as u_D+a≥x_i−η_i−δ. Thus in fact
u_N+b belongs to (3η_i/4,13η_i/4) on both arms. B₁₂(0,0) is the true
mixed mean. The same cross-product argument shows B₁₂(a,b)=o(1)
uniformly for a≥.025: any contributing difference of the shortened
products must now be ≪T^(.020−a−b), and exact equality is still impossible
since the new denominators remain in disjoint shifted bands.

RationalCorner (2) applies with this B₁₂ in place of B_T. Here are the
necessary changes. The two arms need not be identical: divisibility
d|g,e|h imposes the same restrictions on both, and the common phase and
μ(d) cancel against their conjugates. Apply Cauchy separately to the
two coprimality errors. The underlying short ratios have armwise log
spacing ≫T^(−x_i−6η_i), which suffices on w before multiplication by
the uniformly bounded prime factors. Thus the smooth-mask conclusion
and the λ_ξ measure calculation are unchanged. To pass to hard rectangles
use RationalHard with separate smooth redundant N cutoffs, one on
[0,13η_i/4] and zero by 4η_i, and upper D cutoffs T^(x_i+2η_i).
The prime labels remain outside the local calculation. All large-prime
corrections only increase labels; the two base short polynomial bounds
still hold by the indicated separate spacings. Take the Euler product up
to T^.72 so no local label is omitted. Small-prime inclusion-exclusion
costs the same 1/(g_small h_small) by Cauchy. This gives the same
O_δ(λ+1/L)+o(1) strip variation and hence the four corners formula,
independently of strong AH. For the rest it suffices to compute B₁₂
on 0≤a≤.025, 0≤b≤13η₂/4. Outside this region its claimed limit is zero.

## 2. Reflect BOTH arms before comparing them

Write s=a−b. Apply the argument of SpectralMicrobox §1 with the full
taper f_i(v+a) and frequency centre 2−s. One may take a new fixed smooth
K_i supported in (1.60,1.73), equal to one on [1.61,1.72]; this contains
all needed 2−u_p−s with a margin >δ. Before replacing λ the masked
denominator is now at most T^(.111+o(1)) since u_D≤.702 and K_i>1.60;
the product exponent with D is still <.82. Thus the long-D Abel
replacement and the height integration by parts are legal. The plateau
at the original p is not used for this reflection. The same bounded
fourth moments and phase translation apply at fixed parameters, yielding

 χ Y_{i;a,b} = −Φ Σ_{p,n} u_p G_i(u_p) K_i(2−u_n) b_{i,a}(n)
                  D_δ(u_p−u_n+s) (p/n)^(-it) /√(pn) + o_{L²}(1),
 b_{i,a}(n) = Σ_{d|n} μ(d) f_i(1−u_d+a).

The sign of s is positive after reflection: the filter centred at 2−s
acts on frequency 2+u_p−u_n. The common phase cancels in the mixed
mean. All two-sided products p₁ n₂, p₂ n₁ are below T^.76, so smooth
height averaging leaves only equality. Distinct primes force n_i=p_i k
for the SAME k, with |u_k−s|≤δ, thus u_k<.026. On these labels K_i=1;
the terms from divisors of k alone vanish since 1−u_d+a≥.974, and
p_i∤k. Therefore b_{i,a}(p_i k)=−Σ_{d|k}μ(d) f_i(1−u_{p_i}−u_d+a).
Consequently

 B₁₂(a,b) = Σ_{k≥1} W(s−u_k) c₁(k)c₂(k)/k + o(1),
 c_i(k) = Σ_{d|k} μ(d) I_i(a−u_d).                                 (2)

In replacing the prime average by its integral use the classical PNT
with remainder O(exp(−c√L)) on these fixed prime bands, uniformly in
the shifted smooth factor. The squared divisor majorant sums to
O((1+L)^4) harmonically on k≤T^.026, so this replacement costs o(1).

## 3. Exact diffuse cancellation by disjoint shoulders

For any smooth compactly supported real H_i and c_i(k)=Σ_{d|k}μ(d)H_i(u_d),
the harmonic measure c₁(k)c₂(k)/k on u_k has local weak limit

   H₁(0)H₂(0) δ₀ + [∫₀^v H₁'(z) H₂'(z) dz] dv.                      (3)

For completeness take H₁=e^{iξu}, H₂=e^{iτu} first. The Laplace transform
at λ>0 has local Euler factors

  1+(1−r^{iξ/L})(1−r^{iτ/L})/(r^{1+λ/L}−1).

The product is asymptotic to
 ζ(1+λ/L) ζ(1+(λ−iξ−iτ)/L) /
 [ζ(1+(λ−iξ)/L) ζ(1+(λ−iτ)/L)].
Indeed the local differences are O(1/r²) and tend to zero at each fixed
prime. The limit is 1−ξτ/[λ(λ−iξ−iτ)], exactly (3). Absolute transforms
are bounded polynomially in 2+|ξ|+|τ|: bound each difference factor by
min(2,|ξ|u_r) and similarly for τ, split at u_r=1/(2+|ξ|+|τ|), and use
Mertens with partial summation. Fourier inversion and the compact moment
argument of RationalCorner then prove (3), allowing a smooth cutoff on
the H_i beyond the tested v-range.

Here H_i(z)=I_i(a−z). In the visible range W(s−v)≠0 and 0≤z≤v we have
a−z≥b−δ≥−δ. The rising shoulders are thus absent. The only possible
nonzero derivatives I_i'(a−z) require η_i<a−z<3η_i. These intervals
are disjoint, so the entire diffuse integral in (3) vanishes exactly.
The atom is I₁(a)I₂(a)W(s)=I₂(a)W(s) because I₁=1 wherever I₂ is
nonzero on the positive axis. This proves (1). The vanishing is of the
combined diffuse mixed measure, not an assertion that each k>1 has
zero coefficient separately.

