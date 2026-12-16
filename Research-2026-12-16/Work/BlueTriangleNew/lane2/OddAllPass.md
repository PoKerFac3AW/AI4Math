# A two-sided all-pass reduction of the odd imbalance

Paper theorem under ordinary RH. The roots here are roots of two explicit
finite real signal polynomials, NOT zeros of ζ. No zero-location or
independence hypothesis on these polynomials is used. The target and
the odd radial imbalance in RadialWindowCollapse differ by O(K log²K).
This note controls the joint signed effect of all nonlocal phase roots
without a frequency positivity hypothesis.

Let K be a large integer, h=⌈1+log K⌉, m=h³. Use the following real
polynomials, star denoting reversal with respect to the fixed degree K:
 Q*(z)=z^K Q(1/z),      D_j(z)=(1+z+⋯+z^{j−1})/j,
 F(z)=∑_{n=1}^K (Λ(n)−1)z^n,
 G(z)=F(z)+(√K−F(1)) z^{K−m+1}D_m(z),
 B(z)=√K h (1−z^h)D_h(z),        P=G+B+B* .
For |a|<1 let b_a(z)=(1−conj(a))/(1−a) · (z−a)/(1−conj(a)z).
Thus b_a(1)=1. Define the real-symmetric all-pass quotient
 U(z)=∏_{P(a)=0, |a|<1, |1−a|<1/h} b_a(z)
     /∏_{P*(a)=0, |a|<1, |1−a|<1/h} b_a(z).
Roots are repeated by multiplicity. In particular |U|=1 on the circle.
Then for z=exp(iθ) and circle measure dθ/(2π) we have

 tri(K) = −(1/2)∫_{−π}^π cot(θ/2) |G(z)|² Im U(z) dθ/(2π)
           + O(K h²).                                                       (1)

The same error holds if ANY subset of the factors at distance ≥1/h
from 1 is restored in U, uniformly in the selection. To keep real
symmetry one may select whole conjugate pairs. Both numerator and
denominator factors can be changed simultaneously. This removes their
phase even at frequencies arbitrarily close to zero, as opposed to
merely paying for the arc |θ|≥1/h. If the two retained multisets agree,
the right-hand integral is zero. They are not assumed to agree.

## 1. Endpoint and probe pulses

Write T(Q)=∑_{i+j≤K} Q_i Q_j on coefficients numbered from zero.
By RH, |√K−F(1)|≪√K h². The top correction has coefficient size
O(√K/h), sum of squares O(Kh), and no self contribution to T.
Its interaction with F meets at most the first m indices and costs
O(√K h⁶). The low pulse B has sum zero, norm in coefficient ℓ¹ equal
to 2√K h, and ℓ² squared equal to 2Kh. Its interactions with F at
indices ≤K−2h vanish by zero sum; the other F indices cost
O(√K h³). Against the top correction only 2h indices at the very
top matter, costing O(Kh). The high pulse B* sees only the bottom
2h indices of F, and no top correction. The pulse-pulse interaction
costs O(Kh²) even absolutely. Thus T(P)=tri(K)+O(Kh²).
Also P(1)=√K and
 ∫ |P|² + ∫ |G|² ≪ Kh
by Parseval and ∑_{n≤K}Λ(n)²≪Kh.

Fourier inversion of the half-boundary sign, or the identity
PV ∫ z^j/(1−z) dθ/(2π)=1_{j≤0}−1/2, gives
 T(P)=P(1)²/2 + [z^K]P²/2
       −(1/2)∫ cot(θ/2) Im(z^{−K}P(z)²) dθ/(2π).
The coefficient costs O(Kh) by Cauchy. Off the finitely many boundary
zeros, z^{−K}P(z)²=|P(z)|²P(z)/P*(z). The quotient equals the product
of b_a over ALL interior roots of P divided by the analogous product
for P*. Indeed reflection carries each exterior root to the interior
of the reverse polynomial (conjugates occur together); unit-circle
roots cancel, any zero at the origin is counted, and evaluation at 1
fixes the constant. This argument permits a vanishing leading
coefficient by the fixed K reversal.

## 2. One Poisson–Jensen estimate controls both complete lists

Set r=exp(−1/h). Then B(r)≍√K h, since
 (1−r^h)D_h(r)=(1−exp(−1))²/(h(1−exp(−1/h))).
The high pulse at r is exponentially small. Both F(r) and F*(r)
are O(h²) by the geometric series; the correction at r is exponentially
small and its reverse is O(√K) since D_m(r)≪h/m. Consequently both
|P(r)| and |P*(r)| are ≍√K h.

For Q=P or P*, with the Poisson kernel p_r at r, Jensen's inequality
and the normalized L² bound give
 ∑_{Q(a)=0, |a|<1} −log |b_a(r)|
   = ∫ p_r log|Q| − log|Q(r)|
   ≤ (1/2) log(∫ p_r |Q|² / |Q(r)|²) ≪ 1.
Here p_r≤C h, and the equality is the finite Poisson–Jensen formula,
also immediate by factoring out the b_a and applying the harmonic
mean formula to the remaining zero-free polynomial; unit-circle log
singularities follow by radial limit. Since
 1−|b_a(r)|²=(1−r²)(1−|a|²)/|1−r conj(a)|²,
each list satisfies
 ∑_{|a|<1, |1−a|≥1/h} (1−|a|²)/|1−a|² ≪ h.                              (2)
This uses |1−r conj(a)|≤|1−a|+1−r≤2|1−a| on this list.

The angular phase derivative of b_a is (1−|a|²)/|exp(iθ)−a|².
For |θ|≤1/(2h) and any subset in (2), the total absolute phase
derivative is therefore O(h). By normalization at 1, deleting all
selected factors from either side changes the quotient by at most
O(h|θ|) there. Everywhere else the difference is at most two.
Hence the absolute difference AFTER the all-pass factors have been
combined, multiplied by |cot(θ/2)|, is O(h) on the entire circle.
Integration against |P|² costs O(Kh²), as claimed. No upper bound
for the total number of zeros in a thin boundary arc was invoked.

## 3. Removing the artificial pulses from the background power

On the circle |B+B*|≤C√K h min(1,h|θ|), so
 ∫ |(B+B*)cot(θ/2)|² ≪ K h³.
Since ||P|²−|G|²|≤|B+B*|(|P|+|G|), Cauchy gives
 ∫ |cot(θ/2)| ||P|²−|G|²| ≪ Kh².
This is uniform against every phase of modulus one, proving (1).
The correction in G is retained: removing it with the same argument
would be invalid. In particular the value of F(1)² was not charged
at order Kh². The remaining near-root signed phase in (1) is not
bounded by this argument; the real part of the autocorrelation power
alone does not determine it.
