# Low physical frequencies at the sharp lcm edge

Paper supplement to BlueMirrorAssembly and SharpMirrorOperator.
Write F=XY/(GU) for g~G,u~U,v~V,a~Y, g=(q,q'), q=gu<q'=gv,
q'>Q, D=guv>X, P=GUV/X. At a fixed delta in (0,.01), the
remaining low-frequency edge

             G>=X^delta,    F<=X^(delta/2),   P<=8                 (1)

costs O(X log^2 X) after a harmless global adjustment of the
lower edge of the middle band. This is also valid for the global
smooth cutoff average in SharpMirrorSmoothGlobal. The other
low-frequency boxes with G>=X^delta and P>8 are already covered
in that global variant by SharpMirrorTriple §5, and high F by
SharpMirrorOperator or MirrorLogCarrier §5. No estimate of small
G is implied.

First increase the lower middle cutoff of BlueMirrorAssembly
from L^8/X to L^B/X for a sufficiently large fixed B. The cost
on the WHOLE original triangle is O_B(X(1+log L)^3) by its §1,
using the identical large-window estimates from h>>X/L^B.
All subsequent tail and variation arguments are unchanged.
With the retained cut one has F>>L^B on a contributing box.
This modification is not a claim that individual discarded
denominator selections were small.

On (1), U,V<<F because V=P F/Y, U<<V; hence G>>X/F^2 from
P>>1. Work with the original narrow kernels in the coordinate
t=X(alpha-a/(gu)), |t|<<L^3. The nonzero integer
k=a v-a' u has size O(P L^3), since both kernels are present,
and the second numerator a' is fixed by a,u,v,k. Equality k=0
is impossible by reducedness and distinct denominators. For
fixed a,u,k with (a,u)=1 there are O(V/U) possible v in the
prescribed residue class, since V>>U (also true when u=1).
Thus at most O(Y V L^3) tuples occur. Both a,a' are O(F)
since q,q'<=3X and the two physical frequencies differ by O(L^3).

Open the two harmonic indices m1,m2 in the denominator amplitudes.
As in SharpMirrorTriple §1 the outside scale at fixed t, apart
from their harmonic weights and logs, is X/(G V Y). The g sum
has arithmetic weight mu(g)^2 with (g,E)=1, E=u v a a' m1 m2.
Its phase is e(Xa/(g u)) and all other factors have sup plus
variation O(L^C) after normalization, for an absolute C. Indeed
the fast difference in the second kernel is X k/(g u v)=O(L^3)
throughout the doubled range for the selected k, with the same
bound on its log derivative. The first kernel is fixed. The
normalized W multiplier varies boundedly, both logarithms have
bounded variation up to logs, and all sharp denominator and
lcm cuts are intervals at this stage. Smooth partitions of g
also have bounded variation.

For every subinterval of g~G the signed g sum is bounded by

         O( tau(E) (G/F + F sqrt(G)) ).                          (2)

Expand squarefreeness and the coprimality into progressions of
step w=[b^2,c], b<<sqrt(G), c|E. A sum on such a progression
differs from the corresponding integral divided by w by O(1+F)
by ordinary summation versus integration using total variation.
The integral is O(G/F) by first-derivative integration by parts.
Sum using w>=b^2. This proves (2), uniformly also when the step
exceeds the interval length. Since G>>X/F^2, the second term
is smaller than the first on (1). Moreover tau(E) is
O(F^(.1) tau(m1) tau(m2)) by the fixed divisor bound on u v a a'.
The two harmonic divisor weights cost powers of L. Summing over
the tuples and the t interval and applying Abel to (2), the box
therefore costs O(X L^C F^(-.9)), increasing C by an absolute
constant. This is summable even after all dyadic counts by
choosing B sufficiently large. No smoothness across D=X was
required.

