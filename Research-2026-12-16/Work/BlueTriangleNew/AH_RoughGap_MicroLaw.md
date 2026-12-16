# A total-variation law for arbitrary joint small-prime signatures

Use AH_RoughGap_MicroSift; retain its notation on one actual arm. Write
D=dA', N=eB', where d,e contain **all** factors on primes r≤T^κ with
their full valuations. Let C(d,e) be an arbitrary complex function of
these two integers with |C|≤1, allowed to vary with T. No multiplicative,
smoothness, or independence condition is imposed on this mask.
For the original fixed admissible δ put

   Λ_T(C)= E_w χ Y[C(d,e)] conjugate(Φ_T),
   ν_T(d,e)= |k(d)|²/(M²de)

on coprime small-prime pairs d,e, zero otherwise. Assume RH and strong AH.
Then, for κ sufficiently small,

        limsup_T sup_{|C|≤1} |Λ_T(C)−Σ C(d,e)ν_T(d,e)| ≪ κ^{1/3}.   (1)

Thus a signed phase pairing, not an assumed sampling law, is close in
total variation to a fully specified probability distribution. Under ν
different primes are independent. At r the probabilities for the pair
of valuations are

   (0,0): (1−1/r)²,    (1,0): 1/r,    (0,j): (1−1/r)² r^−j, j≥1.

In particular the two coordinates are NOT independent at a given r.
This is a statement for small primes in the order T→∞ then κ↓0. It
does not determine the distribution of the remaining rough factors.

## Uniform proof

For any second fixed sufficiently small width λ>0 one may replace δ
by λ in the first moment Λ_T at cost o(1) uniformly over C. Indeed let
F_C(t)=P_i(t)R_i(0)[C], using MicroSift's redundant denominator cutoff.
The filtered polynomial is simply the superposition of F_C(t+v/L)
with the inverse Fourier weight of D_δ and compensating phase exp(iv)
(using the sign convention of translating by +v/L). For bounded v,
shift the height weight, χ and Φ_T onto the other side. The phase
χ conjugate(Φ_T) at t−v/L equals exp(−iv) times its value at t up
to o_{L²}(1), by Stirling and the phase translation in SpectralMicrobox.
The norm of F_C on enlarged proportional intervals is bounded uniformly
in C by short spacing before multiplication and the P_i bound. Thus
the pairing changes by o(1), uniformly in the mask, after compensation.
The same argument as in MicroSift bounds translation tails, and the
two inverse kernels have total signed mass 1. No assertion of uniform
phase error as λ→0 is used.

Now use λ on all polynomials below, and denote the unmasked rough
normalized polynomial by Z. In MicroSift write S_C for the SHORT Euler
surrogate with its coefficients multiplied by C(d,e), so S=S_1.
The proof of the first estimate in MicroSift (4) applies unchanged:
each reduced representation has a unique small part, and the coefficient
difference is multiplied by C. It gives

   ‖Y[C]−S_C Z‖₂ ≪ κ/λ+o(1),        ‖Y[C]‖₂ ≪ 1.

The latter follows from short spacing before multiplication. Moreover
‖S_C‖₂≤1+o(1) if the redundant cutoff F is chosen between zero and
one, by true spacing and the small diagonal. We do not need a uniform
fourth moment of S_C. MicroSift (3) and its short transfer give
‖ |S|−1 ‖₂≤‖ |S|²−1 ‖₂≪κ+o(1). For the unmasked arm SpectralMicrobox
gives ‖Y−Φ_T/χ‖₂≪√λ+o(1); the constant is uniform in sufficiently
small fixed λ. Consequently

   ‖ |S| (|Z|−1) ‖₂ ≤ ‖ |SZ|−1 ‖₂ + ‖ |S|−1 ‖₂
                         ≪ √λ + κ/λ + o(1).

By the preceding norm bounds Λ_T(C)=E_w S_C conjugate(S) |Z|²
up to O(√λ+κ/λ)+o(1). To remove |Z|², apply Cauchy to bound the
absolute error by

   (‖S_C Z‖₂+‖S_C‖₂) ‖ |S| (|Z|−1) ‖₂.

This is the step allowing masks without bounded higher moments. The
remaining E_w S_C conjugate(S) is the diagonal sum of C ν_T times
F(u_d)² F(u_e)² up to a uniform o(1). The removed cutoff costs O(κ²)
by the second moment in MicroSift. Set λ=κ^{2/3}, fixed before sending
T to infinity, to obtain (1).

## Independent common twists and the size of the remaining factor counts

Without strong AH (ordinary RH and high separation suffice), let z_r
be arbitrary unit complex numbers and multiply each arm by the same
mask C(d,e)=∏ z_r^{v_r(d)−v_r(e)} inside its sum. Then

  limsup_T |E_w Y₁[C] conjugate(Y₂[C]) − E_w Y₁ conjugate(Y₂)|
                                    ≪ κ/δ.                          (2)

Indeed S_C now has the same circle fourth-moment bound as S since it
is simply a rotation in every circle. The transfer of (|S_C|²−1) to
the rough inputs follows exactly as in MicroSift. Averaging the z_r
independently on the circles enforces d₁=d₂ and e₁=e₂, by coprimality
of the two labels on each side. This does not bound arbitrary absolute
sums over the unmatched entries. Taking z_r=−1 relocates the sign
of μ(d) to the parity of Ω(e), retaining the squarefree support on d.

For the rough normalized Z of MicroSift the armwise deletion of labels
where either Ω(D) or Ω(N) is outside
[(1−ε)log(1/κ),(1+ε)log(1/κ)], 0<ε<1 fixed, costs
O_ε(κ^{c_ε}) in height L² in the limsup, uniformly in the fixed filter
width, for some c_ε>0. To see this use the same short diagonal as
MicroSift. Each rough harmonic measure, weighted by z^{Ω(n)} for
z=1±ε, has mass ≪_ε κ^−z by the Euler product, also with |k(n)|².
Finite T sufficiently large ensures all remaining primes exceed 2.
Exponential Markov on either tail, the O(κ^−1) other coordinate,
and the squared normalization O(κ²) give exponent
1−z+z log z>0 before taking a square root. Thus an independent proof
must address typical growing numbers of factors as κ↓0, not just a
single fixed low-factor configuration. Neither conclusion is a disproof.

