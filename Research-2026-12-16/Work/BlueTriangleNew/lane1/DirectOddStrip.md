# Sharp and smooth central strips before the arithmetic transfer

Use the actual centered measure dD and additive trace P_{a_V} of lane5/
OddRadialTrace, including its lower cutoff and support through 2K.
Use ordinary RH via estimate (2) there, L=1+log K, H=K/V,
1<=J<=H<=K. Write u=(x+y-K)/H. Then
 P_{a_V}((x+y)/K)=W(u),   W(u)=-(1/(2 pi)) integral b_V(t) sin(tu) dt/t.
Thus W(0)=0 and W has uniformly bounded derivatives on bounded sets.
For the uniformly smooth trace B_V of that note one has
 |integral B_V(x/K) 1_{|x+y-K|<=J} W(u) dD(x)dD(y)|
   << K L^3 J/H.                                                        (1)
With the sharp indicator replaced by a fixed smooth compact profile
psi((x+y-K)/J), the bound improves to K L^2 J/H. These statements
are for the additive trace **before** the cofactor transfer. They
do not follow by inserting a hard cutoff into AllPowerCoprime.
In particular the transfer of the entire shell does not identify
the two central strips termwise.

## Proof

Replace the smooth continuous part on each axis by the same density
sampled at the positive integers. Against either kernel the error
in this replacement on one axis is O(J/H) uniformly on the other:
the kernel has that supremum and total variation including the jumps,
and the physical cutoff and B_V have bounded supremum and variation.
Use the bounded discrepancy of the unit lattice and Lebesgue measure.
The other axis has total variation O(K) by Chebyshev. Denote the
resulting signed lattice sequences by f (with B_V) and g (without).

In cyclic frequency on [-1/2,1/2] they satisfy
 integral_{|alpha|<=u} (|fhat|^2+|ghat|^2) dalpha << L^2 (1+K u).
Indeed at small fixed frequencies the replacement in the transform
of D is O(1) by geometric series and partial summation, so apply
OddRadialTrace (2); for larger ranges use lattice Parseval, with
sum of squared weights O(KL). Multiplication by B_V is harmless:
extend smoothly with uniform compact support, invert it in the
variable x/K and apply Minkowski, enlarging u to u+|t|/K at each
dual frequency t. Whole periods if necessary cost O(KL) each and
are absorbed by rapid decay in t. This argument uses only the
one-dimensional estimate, not an unproved signed two-point result.

The finite sequence k -> 1_{|k-K|<=J} W((k-K)/H) has transform
 << (J/H) min(J,1/||alpha||)
by variation. Fourier inversion and Cauchy first on |alpha|<=1/(2J),
then on dyadic shells doubling out to 1/2, give O(K L^2 J/H)
per shell because J<=K. There are O(L) shells. For the smooth cut
two discrete differences give instead
 << (J/H) J (1+J||alpha||)^(-2),
by the derivative bounds and compact support, so the sum is geometric.
This proves both estimates, allowing complex profiles as well.

Consequently on O(L) dyadic bands the sharp strips J<=H/L^2
or smooth strips J<=H/L together cost O(K L^2). If J<1 is desired,
the lattice term vanishes at integral K since W(0)=0 and the same
continuous-to-lattice error bound O(KJ/H) applies. These restrictions
leave the critical displacements of order H untreated. If W is a
narrower transition than the displayed profile, the uniform derivative
bounds have to be checked again; a bare sign jump does not qualify.
