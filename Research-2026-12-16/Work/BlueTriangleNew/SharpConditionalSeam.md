# Conditional seam at sqrt(M)/log log N with true hard-edge masks

This is a separate paper branch of SharpDistinctAliases sections 16-17,
not an estimate under ordinary RH alone. Assume Dirichlet GRH including
ordinary RH. For the signed sharp reduction one may dispose of the
union over ALL larger prime scales whenever the smaller selected scale
satisfies
 A <= sqrt(M)/J,    M=N/H,    L=log(2N), J=log(2L).
The aggregate is O(N L^2). Within any O(L/J) chosen shells the bound
allows A<=sqrt(M) instead, using the mixed estimate below and the
intersection estimate explained at the end. No claim about the
entire triangle, or about an unconditional Lean proof, is made.

## 1. Energy and the signed reduction

Use exactly the arithmetic sequences P,Q,E of SharpDistinctAliases
section 16, with P now all selected primes in boxes A<=sqrt(M)/J.
The following norm argument works even at A<=sqrt(M). Nonempty
P implies H<=8 sqrt(M), hence H^3<=64N and M>>N^(2/3). The term
i=1 is killed by w0. After Poisson only signed nonzero k with
|k|<=4p/H need be kept in the definition of the shell norm:
as in SharpDistinctAliases section 2, all other transformed profiles
are rapidly small by Gevrey decay. For the remaining p,k the real
frequencies Nk/p are distinct and spaced by at least N/(4M)=H/4
because p is prime and |k|<p. To avoid any logarithmic separation
condition, extend the m integral only for this retained sum to the
whole real line. Plancherel bounds its squared shell norm by
 N^2/M integral |w0(x)|^2
     |sum_{p,k} (log p)/p e(Nkx/p)|^2 dx
 << N^2/M sum_p (p/H) (log p)^2/p^2 << N L^2.
Indeed dominate the weight by a fixed smooth compactly supported
majorant on [0,2]. Its Gram matrix has absolutely bounded row sums
by quadratic Fourier decay and the spacing. This proves the energy
estimate without requiring truncation of a packet at L^6.

Consequently B(P,E) is within budget, by (5) of SharpVaughanBridge
summed first over physical scales, then geometrically in H as in
SharpDistinctAliases section 17. Replacing Q+E by the negative
Lambda sum has only rapid errors there. The union contributes
2B(P,Q)-B(P,P) with the same-prime term subtracted, which is itself
within budget by section 4 of SharpVaughanBridge. For B(P,P) with
A<=sqrt(M), actual prime products satisfy pq<=4N/H<N/J. Hence
the entire intersection already fits by SharpDistinctAliases
sections 1-3, whether or not we use the smaller 1/J threshold.

## 2. Freeze the edge before character orthogonality

The nontrivial mixed expression on one box is equation (34):
 sum_p log p sum_t W(-t/H) sum_{n=N+t mod p}
   Lambda(n) w0(n/N) w0((N+t-n)/N).
The second w0 permits only positive multiples; i=1 vanishes.
Freeze its argument at 1-n/N. Since ||w0'||_infinity<<L^2,
the total absolute error per box is at most
 C sum_p log p (N/p+1) L (L^2/N) sum_t |t W(-t/H)|
 << L^3 H^2.
This saves a fixed power since H^3<=64N. In particular the
character t block below is separated without losing sqrt(H).
Put F(x)=w0(x)w0(1-x). Nonunits n=p^j cost O(A L^2) per box
by the same progression sum as in section 16. The principal
character has full t sum zero by Poisson, since H>L^2 and the
transform of W is supported in 1/2<=|v|<=2. Excluding p|N+t
costs O(1) per prime inside that sum since H<4p. The total
principal cost is O(N) by Chebyshev.

## 3. Uniform GRH estimate for the actual N-dependent endpoints

For a nonprincipal character chi modulo a retained prime p put
 X(chi)=sum_n Lambda(n) chi(n) F(n/N).
We have uniformly
 |X(chi)| << sqrt(N) L J.                                        (1)
Here J is intentional: we do not assume a fixed smooth mask at
the reflected edge. For the Mellin transform f(s)=integral
F(x)x^(s-1)dx and 1/4<=sigma<=2,
 |f(sigma+it)| << min(1,1/|t|,L^2/|t|^2).
This follows by two ordinary partial integrations, using
||F'||_1<<1, ||F''||_1<<L^2, and support in (0,1).

For clarity, the required standard contour estimates can be seen
locally. At center 2+it the Euler product gives an absolute positive
lower bound for |L(s,chi)|, and out to radius 1.97 partial summation
using character partial sums <=p gives |L(s,chi)|<<p(2+|t|).
Jensen bounds the number of zeros out to radius 1.93 by
O(log(p(2+|t|))). In particular on GRH this counts all zeros
within one unit of height t since sqrt(1.5^2+1)<1.93.
On radius 1.80 the logarithmic derivative is a sum of the simple
fractions for zeros in radius 1.90 (with multiplicity), plus
O(log(p(2+|t|))). To see this divide the L function by the
corresponding disk Blaschke factors for radius 1.95; the quotient
has the same boundary modulus, no zero in radius 1.90, and
a central lower bound as before. Apply Borel-Caratheodory to its
logarithm, normalized to be real at the center, and Cauchy to
the derivative. The regular terms from the factors are bounded
per zero on the smaller disk.

Shift the Mellin integral of -(L'/L)(s,chi) f(s) N^s from 2
to 1/4. The left line is bounded by the local estimate since all
zeros under consideration are at real part 1/2. Horizontal
heights tending to either infinity can be chosen separated by
a constant times 1/log(p(2+|t|)) from every zero ordinate by the
unit-interval count, giving there the square of that logarithm as
a bound for the derivative ratio. Horizontal integrals vanish.
The left integral costs O(N^(1/4) L J); the zero residues cost
 O(sqrt(N) sum_{j>=0} log(p(2+j)) min(1/(1+j),L^2/(1+j)^2))
 << sqrt(N) L J,
as claimed. This uses no cancellation among Dirichlet zeros.

## 4. The t energy and final sum

Write T(chi)=sum_t W(-t/H) conjugate(chi(N+t)). By character
orthogonality
 (1/(p-1)) sum_chi |T(chi)|^2
 <= sum_{a mod p} (sum_{t=a mod p} |W(-t/H)|)^2 << H
by the O(1) uniform progression bound and the total O(H) mass.
Thus Cauchy in characters and (1) bound the nonprincipal part by
 C A sqrt(N H) L J
per box. Summing A geometrically through sqrt(M)/J gives O(N L)
per shell. The principal terms cost O(N L) per shell as well.
There are O(L) shells, proving the assertion. On a subset of at
most O(L/J) shells the nonprincipal cost with upper endpoint
sqrt(M) is O(N L J) per shell and the same global budget suffices.
The interior-mask variant with uniformly bounded derivative norms
through order two has no J, but the sharp problem uses the actual
cutoff and that stronger full-range claim is not made.

