# Constant-product RMS with one joint cutoff across shells

Continue VaughanConstantProduct on a unit-step s grid of cardinality
comparable with L=log K. All notation and fixed margins there apply.
Then, at fixed K, with normalized counting measure,
  (average_s |B(f,f)-B(T_s,T_s)|^2)^(1/2) << K (1+J)^(3/2).            (1)
This also holds for normalized Lebesgue s by weighted Cauchy.

Proof on the grid. Keep the visible prime denominators only. The
discarded terms have power-saving norm squared uniformly as before.
Use the physical shell Hilbert norm with dm/M, and put
 R_b(m)=sqrt(K/b) sum_a bhat(Ka/b-m),
where b in the subscript is a reduced denominator, bhat denotes
the Fourier transform of the fixed interior mask on that side,
and the sum is over (a,b)=1 with |Ka/b| in [M/2,3M].
As in VaughanPhysicalEnergy section 2, distinct centers are separated
by at least 1, and the number for each b is O(b/H).
Consequently ||sum_b x_b R_b||^2 << sum_b |x_b|^2:
the Gram row bound for the individual translated profiles is O(1)
with dm, and K/(M b) times the numerator count is O(1).
Define F_b to be the signed shell product of the f transform with
R_b, including phi and e(-m). By duality sum_b |F_b|^2 << E(f);
the sign and conjugation convention do not affect this inequality.

With C(s,b)=sqrt(b) C_b(prime;s), the main part of B(f,I_s) is
 -sqrt(K) sum_b C(s,b) F_b.
The row squared masses are at most A=O((1+J)^2/L), and every column
is nonzero in at most D=O(1+J) rows by VaughanConstantProduct.
BlueVisibleBessel.sparse_projection gives
 sum_s |sum_b C(s,b) F_b|^2 <= A D sum_b |F_b|^2.
Multiply by K and divide by the grid size. The RH estimate
E(f)<<K L^2 gives the claimed RMS for this mixed product.
For the other mixed term repeat with the sides interchanged.
The square of I_s is bounded individually by O(K(1+J)^2/L),
which suffices. This proves (1). In the continuous version one uses
|average w C_b|^2 <= O((1+J)/L) average |w C_b|^2
for arbitrary w of normalized L2 norm one, then sums against b
using the uniform row bound and applies L2 duality.

For any collection of O(L) shells with uniform margins, a common s
grid, and J_H<=L^(2/3), Minkowski gives
 (average_s (sum_H |B_H(f,f)-B_H(T_{s,H},T_{s,H})|)^2)^(1/2)
      << K L^2.
At least half the grid therefore meets this total bound with an
enlarged constant. The same U1=exp(s) is used on every shell and the
other cutoff V_H=H exp(J_H-s) is shell-dependent. This is a bound
on the sum of errors, not on the remaining signed squares.

Lean 4.36 checked the complex finite sparse-projection inequality
in BlueVisibleBessel.lean, with only propext, Classical.choice,
Quot.sound. The support calculation, analytic transfer and RH
estimate are paper arguments only.
